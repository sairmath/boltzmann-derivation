module

public import Boltzmann.HardSphere.TruncatedCorrelation
public import Boltzmann.Statistical.ConfigurationAppendTonelli

/-!
# The actual initial law (1.7) supplies the sector and factorial L1 bounds

The initial density is the original normalized grand-canonical density,
with the hard-core indicator and no factorial inside a sector. Probability
normalization of the one-particle law gives a uniform activity-power
majorant for each sector mass. Summing with the original tail weight 1/n!
at particle number s+n gives a finite exponential majorant. These are
initial-law results, independent of any supplied dynamics or final bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open MeasureTheory Statistical
open scoped ENNReal
noncomputable section

/-- The original normalized sector mass is bounded by the activity power,
using only the genuine one-particle probability law. -/
theorem section4_lintegral_initialSectorDensity_le_activity
    {d N : ℕ} (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ point : Configuration d N, initialSectorDensity epsilon f0 point) ≤
      boltzmannGradActivity d epsilon ^ N := by
  calc
    _ ≤ ∫⁻ point : Configuration d N,
        boltzmannGradActivity d epsilon ^ N * productDensity f0 point := by
      apply lintegral_mono
      intro point
      have normalized : (grandCanonicalPartitionFunction d epsilon f0)⁻¹ ≤ 1 :=
        ENNReal.inv_le_one.mpr (one_le_grandCanonicalPartitionFunction d epsilon f0)
      unfold initialSectorDensity
      calc
        _ ≤ 1 * unnormalizedInitialSectorDensity epsilon f0 point :=
          mul_le_mul_left normalized _
        _ ≤ _ := by
          classical
          by_cases allowed : Boltzmann.Nonoverlap epsilon point <;>
            simp [unnormalizedInitialSectorDensity, nonoverlapIndicator, allowed]
    _ = _ := by
      rw [lintegral_const_mul'' _ (measurable_productDensity f0.measurable_toFun).aemeasurable,
        lintegral_productDensity_eq_one, mul_one]

/-- Every real version of the original sector density is integrable;
no integrability input for the sector is assumed. -/
theorem section4_integrable_initialSectorDensity_toReal
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun point : Configuration d N => (initialSectorDensity epsilon f0 point).toReal) := by
  apply integrable_toReal_of_lintegral_ne_top
    (measurable_initialSectorDensity f0.measurable_toFun).aemeasurable
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d positive))
    (section4_lintegral_initialSectorDensity_le_activity epsilon f0)

/-- A finite one-particle density gives a finite original sector density
at EVERY configuration, retaining its hard-core indicator. -/
theorem section4_initialSectorDensity_ne_top
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (point : Configuration d N) :
    initialSectorDensity epsilon f0 point ≠ ⊤ := by
  rw [initialSectorDensity_eq]
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (grandCanonicalPartitionFunction_ne_zero d epsilon f0))
        (ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d positive))
    · exact ENNReal.prod_ne_top (fun particle _ => finite (point particle))
  · classical
    by_cases allowed : Boltzmann.Nonoverlap epsilon point <;>
      simp [nonoverlapIndicator, allowed]

/-- The original (1.7) law inhabits the existing initial-sector interface.
Only pointwise finiteness of the one-particle law remains explicit. -/
def section4OriginalInitialSectorDensity
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (N : ℕ) : Definition48InitialSectorDensity d N where
  positive := initialSectorDensity epsilon f0
  pointwise_finite := section4_initialSectorDensity_ne_top positive f0 finite
  toReal_integrable := section4_integrable_initialSectorDensity_toReal positive f0

/-- The actual real initial sector has the SAME nonnegative mass.
In particular converting to real values loses no mass at infinite points. -/
theorem section4_lintegral_enorm_initialSectorDensity
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) :
    (∫⁻ point : Configuration d N, ‖(initialSectorDensity epsilon f0 point).toReal‖ₑ) =
      ∫⁻ point : Configuration d N, initialSectorDensity epsilon f0 point := by
  apply lintegral_congr
  intro point
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (section4_initialSectorDensity_ne_top positive f0 finite point)]

/-- The original factorial tail of initial sector L1 norms is finite
for every retained particle number. The weight is 1/n!, not 1/(s+n)!. -/
theorem section4_initialGrandCanonicalL1_ne_top
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (s : ℕ) :
    (∑' n : ℕ, inverseFactorial n *
      ∫⁻ point : Configuration d (s + n), ‖(initialSectorDensity epsilon f0 point).toReal‖ₑ) ≠ ⊤ := by
  have activityFinite := boltzmannGradActivity_ne_top d positive
  apply ne_top_of_le_ne_top (b := boltzmannGradActivity d epsilon ^ s *
    ∑' n : ℕ, inverseFactorial n * boltzmannGradActivity d epsilon ^ n)
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top activityFinite)
      (tsum_inverseFactorial_mul_pow_ne_top activityFinite)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [section4_lintegral_enorm_initialSectorDensity positive f0 finite]
    calc
      _ ≤ inverseFactorial n * boltzmannGradActivity d epsilon ^ (s + n) :=
        mul_le_mul_right (section4_lintegral_initialSectorDensity_le_activity epsilon f0) _
      _ = _ := by rw [pow_add]; ac_rfl

end
end Boltzmann.HardSphere
