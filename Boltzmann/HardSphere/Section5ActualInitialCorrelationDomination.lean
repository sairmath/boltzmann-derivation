module

public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation

/-!
# The actual initial correlation is bounded by the initial tensor

For the first exceptional layer, retain the tail nonoverlap indicator in
the original initial law. Its complete factorial sum is the same partition
function, so normalization cancels with coefficient one. This is a bound
on the actual correlation, not on individual initial cumulants or forests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Statistical Section4ActualAE
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem initial_tensor_append {d s n : ℕ}
    (f0 : OneParticleProbabilityDensity d)
    (head : Configuration d s) (tail : Configuration d n) :
    productDensity f0 (appendConfiguration head tail) =
      productDensity f0 head * productDensity f0 tail := by
  unfold productDensity
  rw [Fin.prod_univ_add]
  simp only [appendConfiguration_castAdd, appendConfiguration_natAdd]

private theorem initial_tail_indicator {d s n : ℕ} (epsilon : ℝ)
    (head : Configuration d s) (tail : Configuration d n) :
    nonoverlapIndicator d (s + n) epsilon (appendConfiguration head tail) ≤
      nonoverlapIndicator d n epsilon tail := by
  by_cases allowed : Nonoverlap epsilon (appendConfiguration head tail)
  · have restricted : Nonoverlap epsilon tail := by
      intro i j distinct
      have different : Fin.natAdd s i ≠ Fin.natAdd s j := by
        intro equal
        apply distinct
        apply Fin.ext
        have values := congrArg Fin.val equal
        change s + i.val = s + j.val at values
        omega
      simpa only [appendConfiguration_natAdd] using
        allowed (Fin.natAdd s i) (Fin.natAdd s j) different
    simp only [nonoverlapIndicator_of_nonoverlap allowed,
      nonoverlapIndicator_of_nonoverlap restricted, le_refl]
  · rw [nonoverlapIndicator_of_not_nonoverlap allowed]
    exact bot_le

private theorem initial_rescaling_activity (d s n : ℕ)
    {epsilon : ℝ} (positive : 0 < epsilon) :
    correlationRescaling d epsilon s * boltzmannGradActivity d epsilon ^ (s + n) =
      boltzmannGradActivity d epsilon ^ n := by
  let x : ℝ≥0∞ := ENNReal.ofReal epsilon
  have nonzero : x ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr positive)
  unfold correlationRescaling boltzmannGradActivity
  change x ^ ((d - 1) * s) * ((x⁻¹) ^ (d - 1)) ^ (s + n) =
    ((x⁻¹) ^ (d - 1)) ^ n
  rw [pow_add, ← pow_mul, Nat.mul_comm (d - 1) s, ← ENNReal.inv_pow]
  exact ENNReal.mul_inv_cancel_left (pow_ne_zero _ nonzero)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem initial_scaled_sector_le {d s n : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (head : Configuration d s) (tail : Configuration d n) :
    correlationRescaling d epsilon s *
        initialSectorDensity epsilon f0 (appendConfiguration head tail) ≤
      productDensity f0 head * initialSectorDensity epsilon f0 tail := by
  rw [initialSectorDensity_eq, initialSectorDensity_eq, initial_tensor_append]
  calc
    _ = (productDensity f0 head *
          ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
            (correlationRescaling d epsilon s * boltzmannGradActivity d epsilon ^ (s + n)) *
            productDensity f0 tail)) *
        nonoverlapIndicator d (s + n) epsilon (appendConfiguration head tail) := by ac_rfl
    _ = (productDensity f0 head *
          ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
            boltzmannGradActivity d epsilon ^ n * productDensity f0 tail)) *
        nonoverlapIndicator d (s + n) epsilon (appendConfiguration head tail) := by
      rw [initial_rescaling_activity d s n positive]
    _ ≤ (productDensity f0 head *
          ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
            boltzmannGradActivity d epsilon ^ n * productDensity f0 tail)) *
        nonoverlapIndicator d n epsilon tail :=
      mul_le_mul_right (initial_tail_indicator epsilon head tail) _
    _ = _ := by ac_rfl

private theorem initial_positive_correlation_le {d s : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (head : Configuration d s) :
    actualTruncatedPositiveCorrelation hd positive (fun _ => 1) 0 1 0 f0 s head ≤
      productDensity f0 head := by
  have scaleFinite : correlationRescaling d epsilon s ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have tensorFinite : productDensity f0 head ≠ ⊤ :=
    ENNReal.prod_ne_top (fun particle _ => finite (head particle))
  change correlationRescaling d epsilon s *
    (∑' n : ℕ, inverseFactorial n * ∫⁻ tail : Configuration d n,
      initialSectorDensity epsilon f0 (appendConfiguration head tail)) ≤ _
  calc
    _ = ∑' n : ℕ, inverseFactorial n * ∫⁻ tail : Configuration d n,
        correlationRescaling d epsilon s *
          initialSectorDensity epsilon f0 (appendConfiguration head tail) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [lintegral_const_mul' _ _ scaleFinite]
      ac_rfl
    _ ≤ ∑' n : ℕ, inverseFactorial n * ∫⁻ tail : Configuration d n,
        productDensity f0 head * initialSectorDensity epsilon f0 tail := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply mul_le_mul_right
      exact lintegral_mono (initial_scaled_sector_le positive f0 head)
    _ = productDensity f0 head *
        (∑' n : ℕ, inverseFactorial n * ∫⁻ tail : Configuration d n,
          initialSectorDensity epsilon f0 tail) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [lintegral_const_mul' _ _ tensorFinite]
      ac_rfl
    _ = productDensity f0 head := by
      have mass := totalInitialGrandCanonicalMass_eq_one positive f0
      unfold totalInitialGrandCanonicalMass at mass
      simp only [initialSectorMeasure, sectorMeasure_apply _ MeasurableSet.univ,
        setLIntegral_univ] at mass
      rw [mass, mul_one]

/-- The actual initial factorial correlation is dominated by the original
initial tensor, at every particle number. This supplies the first error
PAPER input directly; no initial cumulant or forest estimate is a premise. -/
theorem ae_actualInitialCorrelation_abs_le_tensor {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (N : ℕ) :
    ∀ᵐ initial : Configuration d N ∂volume,
      |actualSignedCorrelation epsilon
        (fun _ point => (initialSectorDensity epsilon f0 point).toReal) N initial| ≤
        ∏ particle : Fin N, (f0 (initial particle)).toReal := by
  have read := ae_actualTruncatedPositiveCorrelation_finite_toReal hd positive
    (fun _ => 1) 0 1 (by norm_num) 0
    (by intro layer positiveLayer bounded; omega) f0 finite N
  filter_upwards [read] with initial same
  change _ ∧ (actualTruncatedPositiveCorrelation hd positive (fun _ => 1) 0 1 0 f0 N initial).toReal =
    actualSignedCorrelation epsilon
      (fun _ point => (initialSectorDensity epsilon f0 point).toReal) N initial at same
  rw [← same.2, abs_of_nonneg ENNReal.toReal_nonneg]
  have comparison := ENNReal.toReal_mono
    (show productDensity f0 initial ≠ ⊤ from
      ENNReal.prod_ne_top (fun particle _ => finite (initial particle)))
    (initial_positive_correlation_le hd positive f0 finite initial)
  simpa only [productDensity, ENNReal.toReal_prod] using comparison

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
