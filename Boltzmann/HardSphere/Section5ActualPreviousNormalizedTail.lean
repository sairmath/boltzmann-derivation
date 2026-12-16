module

public import Boltzmann.HardSphere.Section5ActualNormalizedComplementIntegral
public import Boltzmann.HardSphere.Section5ActualInitialTailL1

/-!
# Original previous-sector input in the normalized complementary integral

The existing normalized block map is exactly the original one-based chart,
with only its proved particle-count equality inserted. Apply the actual
conditional mass law to the original previous-layer density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal
noncomputable section
local instance previousNormalizedComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem sector_count_congr {d P Q : ℕ}
    (sector : ∀ N, Configuration d N → ℝ) (equal : P = Q)
    (first : Configuration d P) (second : Configuration d Q)
    (same : ∀ index, first index = second (Fin.cast equal index)) :
    sector P first = sector Q second := by
  subst Q
  exact congrArg (sector P) (funext same)

variable {d ell s n : ℕ} {parameters : Definition57Parameters}
  (retained : Definition510Equation517PhysicalRetainedClass (s + n) ell s parameters)

local notation "m" => definition537PhysicalRetainedParticleCount retained
local notation "fullChart" => definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv d retained

private theorem sector_block_read (sector : ∀ N, Configuration d N → ℝ)
    (initial : Definition51FullConfiguration d (s + n)) :
    sector (s + n) (definition51FullConfigurationEquiv d (s + n) initial) =
      sector (m + ((s + n) - m)) ((fullChart) initial) := by
  apply Eq.symm
  apply sector_count_congr sector (definition538PhysicalMarginalNormalizedBlockCount_eq_ambient retained)
  intro index
  rw [definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv_apply,
    definition51FullConfigurationEquiv_apply]
  apply congrArg initial
  apply Subtype.ext
  rfl

/-- Each original normalized complementary-T integral is exactly the
standard tail integral of the unchanged previous actual sector density. -/
theorem ae_actualPreviousNormalizedComplement_integral
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Lambda Gamma : ℕ) (tau : ℝ≥0) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (currentCap : 1 ≤ Lambda) (f0 : OneParticleProbabilityDensity d) :
    ∀ᵐ head : Configuration d m ∂volume,
      (∫ tail : Configuration d ((s + n) - m),
        phaseFiberSumReal (actualSubsetExtendedFlow
          (definition538PhysicalRetainedNormalizedDiscardedParticleSubset retained)
          hd positive Lambda Gamma tau)
          (actualPreviousLayerDensity hd positive caps Gamma tau L f0 (s + n))
          ((fullChart).symm (appendConfiguration head tail))) =
        ∫ tail : Configuration d ((s + n) - m),
          actualTruncatedInitialSector hd positive caps Gamma tau L f0
            (m + ((s + n) - m)) (appendConfiguration head tail) := by
  filter_upwards [ae_actualNormalizedComplement_integral retained hd positive Lambda Gamma tau currentCap
    (actualPreviousLayerDensity hd positive caps Gamma tau L f0 (s + n))
    (integrable_actualPreviousLayerDensity hd positive caps Gamma tau L capPositive f0 (s + n))]
    with head law
  refine law.trans ?_
  apply integral_congr_ae
  filter_upwards [] with tail
  change actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n)
    (definition51FullConfigurationEquiv d (s + n) ((fullChart).symm (appendConfiguration head tail))) = _
  rw [sector_block_read retained (actualTruncatedInitialSector hd positive caps Gamma tau L f0),
    MeasurableEquiv.apply_symm_apply]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
