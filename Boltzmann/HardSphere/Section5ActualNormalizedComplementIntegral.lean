module

public import Boltzmann.HardSphere.Section5ActualSubsetConditionalIntegral
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalTailCoordinates

/-!
# Actual complementary T in the original normalized tail coordinates

Reuse the existing physical retained/discarded coordinate maps and their
exact append identity. Actual conditional T mass becomes the literal
standard-tail integral in the parentheses of (5.38).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section
local instance normalizedComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d ell s n : ℕ} {parameters : Definition57Parameters}
  (retained : Definition510Equation517PhysicalRetainedClass (s + n) ell s parameters)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)

local notation "discarded" => definition538PhysicalRetainedNormalizedDiscardedParticleSubset retained
local notation "m" => definition537PhysicalRetainedParticleCount retained
local notation "fullChart" => definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv d retained
local notation "headChart" => definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv d retained
local notation "tailChart" => definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv d retained

/-- In the original normalized retained/tail chart, actual complementary
T disappears from each legitimate conditional integral in (5.38). -/
theorem ae_actualNormalizedComplement_integral
    (capPositive : 1 ≤ Lambda) (density : Definition51FullConfiguration d (s + n) → ℝ)
    (inputL1 : Integrable density volume) :
    ∀ᵐ head : Configuration d m ∂volume,
      (∫ tail : Configuration d ((s + n) - m),
        phaseFiberSumReal (actualSubsetExtendedFlow discarded hd positive Lambda Gamma query) density
          ((fullChart).symm (appendConfiguration head tail))) =
        ∫ tail : Configuration d ((s + n) - m), density ((fullChart).symm (appendConfiguration head tail)) := by
  have pull := ((measurePreserving_definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
    d retained).symm headChart).quasiMeasurePreserving
  filter_upwards [pull.ae (ae_actualSubsetOperator_fixedComplement_integrable_integral
    discarded hd positive Lambda Gamma query capPositive density inputL1)] with head law
  let frozen := (headChart).symm head
  have appendRead (tail : Configuration d ((s + n) - m)) :
      (fullChart).symm (appendConfiguration head tail) =
        definition51MergeConfiguration discarded ((tailChart).symm tail) frozen := by
    apply (fullChart).injective
    rw [MeasurableEquiv.apply_symm_apply, definition538PhysicalMarginalNormalizedMerge_eq_appendConfiguration]
    simp only [frozen, MeasurableEquiv.apply_symm_apply]
  have changeIntegral (f : Definition51FullConfiguration d (s + n) → ℝ) :
      (∫ tail : Configuration d ((s + n) - m), f ((fullChart).symm (appendConfiguration head tail))) =
        ∫ selected : Configuration d (actualSubsetParticleCount discarded),
          f ((actualSubsetProductCoordinates discarded).symm (selected, frozen)) := by
    simp_rw [appendRead]
    have tailIntegral := ((measurePreserving_definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
      d retained).symm tailChart).integral_comp'
        (fun point => f (definition51MergeConfiguration discarded point frozen))
    have selectedIntegral := ((measurePreserving_definition51SubsetConfigurationEquiv d discarded).symm
      (definition51SubsetConfigurationMeasurableEquiv d discarded)).integral_comp'
        (fun point => f (definition51MergeConfiguration discarded point frozen))
    exact tailIntegral.trans selectedIntegral.symm
  exact (changeIntegral _).trans (law.2.2.trans (changeIntegral density).symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
