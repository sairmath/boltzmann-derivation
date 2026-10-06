module

public import Boltzmann.Statistical.SymmetricDensity

/-!
# Grand-canonical initial ensemble

This file encodes paper equations (1.6)-(1.8).  Sector densities are defined
on ambient labeled configuration spaces and vanish off the non-overlap domain.
The factor `1/N!` belongs to the sector law and partition sum; it is not part
of `W₀,N` itself.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- A measurable nonnegative one-particle density of total mass one, as fixed
at the start of paper Definition 1.3. -/
structure OneParticleProbabilityDensity (d : ℕ) where
  toFun : Boltzmann.PhasePoint d → ℝ≥0∞
  measurable_toFun : Measurable toFun
  lintegral_eq_one : ∫⁻ z, toFun z ∂volume = 1

instance {d : ℕ} : CoeFun (OneParticleProbabilityDensity d)
    (fun _ => Boltzmann.PhasePoint d → ℝ≥0∞) :=
  ⟨OneParticleProbabilityDensity.toFun⟩

/-- Tonelli's theorem for the finite product density on labeled
configuration space. -/
theorem lintegral_productDensity {d N : ℕ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    ∫⁻ z : Boltzmann.Configuration d N, productDensity f₀ z ∂volume =
      (∫⁻ z : Boltzmann.PhasePoint d, f₀ z ∂volume) ^ N := by
  induction N with
  | zero =>
      rw [Boltzmann.configuration_volume_eq_pi]
      simp [productDensity, Measure.pi_empty_univ]
  | succ n ih =>
      letI : ∀ _ : Fin n, SigmaFinite
          (volume : Measure (Boltzmann.PhasePoint d)) := fun _ => inferInstance
      letI : SigmaFinite
          (volume : Measure (Boltzmann.Configuration d n)) := by
        rw [Boltzmann.configuration_volume_eq_pi]
        exact Measure.pi.sigmaFinite _
      calc
        ∫⁻ z : Fin (n + 1) → Boltzmann.PhasePoint d,
            productDensity f₀ z ∂volume =
            ∫⁻ z : Boltzmann.PhasePoint d ×
                (Fin n → Boltzmann.PhasePoint d),
              f₀ z.1 * ∏ i, f₀ (z.2 i) ∂volume := by
          rw [← ((volume_preserving_piFinSuccAbove
            (fun _ : Fin (n + 1) ↦ Boltzmann.PhasePoint d) 0).symm).lintegral_comp_emb
                (MeasurableEquiv.measurableEmbedding _)]
          simp [productDensity,
            MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.prod_univ_succ, Equiv.coe_fn_mk,
            Fin.cons_succ, Fin.zero_succAbove, Fin.cons_zero]
        _ = (∫⁻ z : Boltzmann.PhasePoint d, f₀ z ∂volume) *
              ∫⁻ z : Fin n → Boltzmann.PhasePoint d,
                productDensity f₀ z ∂volume := by
          rw [Measure.volume_eq_prod (Boltzmann.PhasePoint d)
            (Boltzmann.Configuration d n)]
          simpa only [productDensity] using
            (lintegral_prod_mul hf₀.aemeasurable
              (measurable_productDensity (N := n) hf₀).aemeasurable)
        _ = (∫⁻ z : Boltzmann.PhasePoint d, f₀ z ∂volume) ^ (n + 1) := by
          rw [ih, pow_succ']

/-- A normalized one-particle density has unit finite-product integral in
every labeled particle-number sector. -/
@[simp]
theorem lintegral_productDensity_eq_one {d N : ℕ}
    (f₀ : OneParticleProbabilityDensity d) :
    ∫⁻ z : Boltzmann.Configuration d N, productDensity f₀ z ∂volume = 1 := by
  rw [lintegral_productDensity f₀.measurable_toFun,
    f₀.lintegral_eq_one, one_pow]

/-- The Boltzmann-Grad activity `ε^(-(d-1))`. The paper always uses this
quantity under the hypotheses `d ≥ 2` and `ε > 0`. -/
def boltzmannGradActivity (d : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ε)⁻¹ ^ (d - 1)

/-- Positive hard-sphere diameter makes the Boltzmann--Grad activity finite,
independently of the dimension. -/
theorem boltzmannGradActivity_ne_top (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    boltzmannGradActivity d ε ≠ ⊤ := by
  apply ENNReal.pow_ne_top
  rw [ENNReal.inv_ne_top]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr hε)

/-- The unlabeled-sector coefficient `1/N!` appearing in equations (1.6) and
(1.8). -/
def inverseFactorial (N : ℕ) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹

@[simp]
theorem inverseFactorial_zero : inverseFactorial 0 = 1 := by
  simp [inverseFactorial]

/-- The numerator of equation (1.7), before multiplication by `Z⁻¹`. -/
def unnormalizedInitialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    boltzmannGradActivity d ε ^ N * productDensity f₀ z *
      nonoverlapIndicator d N ε z

/-- The `N`th positive-sector summand in the partition function (1.8). -/
def partitionSectorTerm (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  inverseFactorial N *
    ∫⁻ z : Boltzmann.Configuration d N,
      unnormalizedInitialSectorDensity ε f₀ z ∂volume

/-- The `N = 0` sector is exactly the vacuum mass one. -/
@[simp]
theorem partitionSectorTerm_zero (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    partitionSectorTerm d ε f₀ 0 = 1 := by
  simp [partitionSectorTerm, unnormalizedInitialSectorDensity, productDensity,
    nonoverlapIndicator, Boltzmann.Nonoverlap]
  rw [Boltzmann.configuration_volume_eq_pi]
  exact Measure.pi_empty_univ _

/-- Excluding overlapping configurations can only decrease the `N`th
partition summand relative to the unconstrained product law. -/
theorem partitionSectorTerm_le (d : ℕ) (ε : ℝ)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) :
    partitionSectorTerm d ε f₀ N ≤
      inverseFactorial N * boltzmannGradActivity d ε ^ N := by
  unfold partitionSectorTerm
  apply mul_le_mul_right
  calc
    ∫⁻ z : Boltzmann.Configuration d N,
        unnormalizedInitialSectorDensity ε f₀ z ∂volume ≤
        ∫⁻ z : Boltzmann.Configuration d N,
          boltzmannGradActivity d ε ^ N * productDensity f₀ z ∂volume := by
      apply lintegral_mono
      intro z
      classical
      by_cases hz : Boltzmann.Nonoverlap ε z <;>
        simp [unnormalizedInitialSectorDensity, nonoverlapIndicator, hz]
    _ = boltzmannGradActivity d ε ^ N := by
      rw [lintegral_const_mul'' _
        (measurable_productDensity f₀.measurable_toFun).aemeasurable,
        lintegral_productDensity_eq_one, mul_one]

/-- The exponential majorant for the partition sum is finite whenever its
activity is finite. -/
theorem tsum_inverseFactorial_mul_pow_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (∑' N : ℕ, inverseFactorial N * a ^ N) ≠ ⊤ := by
  let r : ℝ≥0 := a.toNNReal
  have hr : (r : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha
  have hsReal : Summable (fun N : ℕ ↦ (r : ℝ) ^ N / N.factorial) :=
    Real.summable_pow_div_factorial r
  have hsNN : Summable (fun N : ℕ ↦ r ^ N / (N.factorial : ℝ≥0)) := by
    rw [← NNReal.summable_coe]
    simpa using hsReal
  rw [tsum_congr (fun N ↦ ?_)]
  · exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsNN
  · rw [← hr]
    simp [inverseFactorial, div_eq_mul_inv, Nat.factorial_ne_zero]
    ac_rfl

/-- The partition function in equation (1.8), written literally as the vacuum
mass one plus the sum over `N ≥ 1`. -/
def grandCanonicalPartitionFunction (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, partitionSectorTerm d ε f₀ (n + 1)

/-- Summing the vacuum sector together with every positive sector recovers
the literal partition function. -/
theorem tsum_partitionSectorTerm (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∑' N : ℕ, partitionSectorTerm d ε f₀ N) =
      grandCanonicalPartitionFunction d ε f₀ := by
  rw [tsum_eq_zero_add' ENNReal.summable, partitionSectorTerm_zero]
  rfl

/-- The partition function contains the vacuum mass and is therefore at
least one. -/
theorem one_le_grandCanonicalPartitionFunction (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    1 ≤ grandCanonicalPartitionFunction d ε f₀ := by
  simp [grandCanonicalPartitionFunction]

/-- The partition function cannot vanish, independently of whether its
positive-sector sum is finite. -/
theorem grandCanonicalPartitionFunction_ne_zero (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    grandCanonicalPartitionFunction d ε f₀ ≠ 0 := by
  exact ne_of_gt (zero_lt_one.trans_le
    (one_le_grandCanonicalPartitionFunction d ε f₀))

/-- The grand-canonical partition function is bounded by the exponential
series with Boltzmann--Grad activity. -/
theorem grandCanonicalPartitionFunction_le_activitySeries (d : ℕ) (ε : ℝ)
    (f₀ : OneParticleProbabilityDensity d) :
    grandCanonicalPartitionFunction d ε f₀ ≤
      ∑' N : ℕ, inverseFactorial N * boltzmannGradActivity d ε ^ N := by
  unfold grandCanonicalPartitionFunction
  calc
    1 + ∑' n : ℕ, partitionSectorTerm d ε f₀ (n + 1) ≤
        1 + ∑' n : ℕ,
          inverseFactorial (n + 1) * boltzmannGradActivity d ε ^ (n + 1) := by
      simpa [add_comm] using add_le_add_left
        (ENNReal.tsum_le_tsum
          (fun n ↦ partitionSectorTerm_le d ε f₀ (n + 1))) 1
    _ = ∑' N : ℕ,
        inverseFactorial N * boltzmannGradActivity d ε ^ N := by
      symm
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp

/-- For positive diameter, the paper's partition function is finite. -/
theorem grandCanonicalPartitionFunction_ne_top (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) (f₀ : OneParticleProbabilityDensity d) :
    grandCanonicalPartitionFunction d ε f₀ ≠ ⊤ :=
  ne_top_of_le_ne_top
    (tsum_inverseFactorial_mul_pow_ne_top
      (boltzmannGradActivity_ne_top d hε))
    (grandCanonicalPartitionFunction_le_activitySeries d ε f₀)

/-- Named finiteness property for the partition function. -/
def PartitionFunctionFinite (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : Prop :=
  grandCanonicalPartitionFunction d ε f₀ ≠ ⊤

/-- Positive diameter and the normalized one-particle law discharge the
partition-function finiteness property. -/
theorem partitionFunctionFinite (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) :
    PartitionFunctionFinite d ε f₀ :=
  grandCanonicalPartitionFunction_ne_top d hε f₀

/-- Equation (1.7). There is deliberately no factorial in this density. -/
def initialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
      unnormalizedInitialSectorDensity ε f₀ z

/-- Pointwise expansion of equation (1.7), making the absence of an internal
factorial explicit. -/
theorem initialSectorDensity_eq {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) :
    initialSectorDensity ε f₀ z =
      (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
        boltzmannGradActivity d ε ^ N * productDensity f₀ z *
          nonoverlapIndicator d N ε z := by
  simp [initialSectorDensity, unnormalizedInitialSectorDensity, mul_assoc]

/-- Equation (1.6)'s sector measure. The `1/N!` is applied here, outside the
sector density. -/
def sectorMeasure {d N : ℕ} (W : ConfigurationDensity d N) :
    Measure (Boltzmann.Configuration d N) :=
  inverseFactorial N • (volume.withDensity W)

/-- Measurable sets have exactly the sector probability formula (1.6). -/
theorem sectorMeasure_apply {d N : ℕ} (W : ConfigurationDensity d N)
    {A : Set (Boltzmann.Configuration d N)} (hA : MeasurableSet A) :
    sectorMeasure W A = inverseFactorial N * ∫⁻ z in A, W z ∂volume := by
  rw [sectorMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hA]

/-- The initial sector measure obtained from equation (1.7). -/
def initialSectorMeasure {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    Measure (Boltzmann.Configuration d N) :=
  sectorMeasure (initialSectorDensity (N := N) ε f₀)

/-- The mass of one normalized initial sector is `Z⁻¹` times its
unnormalized partition summand. -/
theorem initialSectorMeasure_univ {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    initialSectorMeasure (N := N) ε f₀ Set.univ =
      (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
        partitionSectorTerm d ε f₀ N := by
  rw [initialSectorMeasure, sectorMeasure_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  unfold initialSectorDensity
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (grandCanonicalPartitionFunction_ne_zero d ε f₀))]
  unfold partitionSectorTerm
  ac_rfl

/-- Total mass of the initial grand-canonical law, summed over particle-number
sectors. -/
def totalInitialGrandCanonicalMass (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' N : ℕ, initialSectorMeasure (N := N) ε f₀ Set.univ

/-- Positive diameter and a normalized one-particle density normalize the
full grand-canonical law to mass one. -/
theorem totalInitialGrandCanonicalMass_eq_one {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (f₀ : OneParticleProbabilityDensity d) :
    totalInitialGrandCanonicalMass d ε f₀ = 1 := by
  unfold totalInitialGrandCanonicalMass
  simp_rw [initialSectorMeasure_univ]
  rw [ENNReal.tsum_mul_left, tsum_partitionSectorTerm]
  exact ENNReal.inv_mul_cancel
    (grandCanonicalPartitionFunction_ne_zero d ε f₀)
    (partitionFunctionFinite d hε f₀)

/-- The unnormalized initial sector density is symmetric. -/
theorem permutationInvariant_unnormalizedInitialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  intro σ z
  unfold unnormalizedInitialSectorDensity
  rw [(permutationInvariant_productDensity f₀) σ z,
    (permutationInvariant_nonoverlapIndicator d N ε) σ z]

/-- The normalized initial sector density is symmetric. -/
theorem permutationInvariant_initialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (initialSectorDensity (N := N) ε f₀) := by
  intro σ z
  unfold initialSectorDensity
  rw [(permutationInvariant_unnormalizedInitialSectorDensity ε f₀) σ z]

/-- The unnormalized initial sector density vanishes off `D_N^ε`. -/
theorem supportedOnNonoverlap_unnormalizedInitialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    SupportedOnNonoverlap ε
      (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  intro z hz
  simp [unnormalizedInitialSectorDensity, nonoverlapIndicator, hz]

/-- The normalized initial sector density vanishes off `D_N^ε`. -/
theorem supportedOnNonoverlap_initialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    SupportedOnNonoverlap ε (initialSectorDensity (N := N) ε f₀) := by
  intro z hz
  rw [initialSectorDensity,
    supportedOnNonoverlap_unnormalizedInitialSectorDensity ε f₀ z hz, mul_zero]

/-- Measurability of the unnormalized sector density follows from
measurability of the one-particle factor. -/
theorem measurable_unnormalizedInitialSectorDensity {d N : ℕ} {ε : ℝ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    Measurable (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  unfold unnormalizedInitialSectorDensity
  exact (measurable_const.mul (measurable_productDensity hf₀)).mul
    (measurable_nonoverlapIndicator d N ε)

/-- The normalized initial sector density is measurable. -/
theorem measurable_initialSectorDensity {d N : ℕ} {ε : ℝ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    Measurable (initialSectorDensity (N := N) ε f₀) := by
  unfold initialSectorDensity
  exact measurable_const.mul (measurable_unnormalizedInitialSectorDensity hf₀)

end

end Boltzmann.Statistical
